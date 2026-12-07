import S1.JointProvenanceBounds

/-!
# Gap #4A: MECE Epistemic Provenance Lattice, Information-Flow Non-Interference, Catala Default-Bilattice Separation, and Partial-Assertion Hybrid Semantics

This module derives the exact algebraic and type-theoretic foundations of a contamination-free
shared semantic workspace:

1. **MECE Epistemic Provenance Lattice & Goguen–Meseguer / DCOI Non-Interference:**
   - Four mutually exclusive, collectively exhaustive assertion origins plus query-local premises:
     `RecordObs` (ground monotonic record assertions `Γ`), `CorpusDecl` (versioned standing corpus
     declarations `D_t`), `DefEq` (guarded partial functional definitions `Δ_def(D_t)`),
     `NormConseq` (non-idempotent Catala default/normative consequences), and `QueryHyp`
     (question-local hypothetical premises `H_q`).
   - `stratumLe_order`: reflexive, antisymmetric, transitive partial order on strata where
     `RecordObs` is orthogonal to `CorpusDecl` and strictly below `DefEq`, `NormConseq`, `QueryHyp`.
   - `workspaceViewNonInterference`: writing or modifying any assertion at stratum `s ≰ L` leaves
     the `L`-observable workspace projection `viewBelow L W` bit-for-bit identical.
   - `crossQuestionIsolation`: Question 1's derived `NormConseq` and `QueryHyp` writes have
     identically zero effect on Question 2's admissible world set and collecting answer set
     (eliminating `USEG_Q4` / `known_primitives` contamination by construction).

2. **Exact Downward-Flow Impossibility Theorems (Root-Cause Proofs for Every Historical Failure):**
   - `corpusToRecordBreaksNoReversal`: illegal flow `CorpusDecl → RecordObs` (`record ▷ source`
     default-on-silence) reverses a settled answer under compatible factual refinement, violating
     Theorem 1 (Galois No-Reversal).
   - `defEqToRecordBreaksBypassedPartiality`: illegal flow `DefEq → RecordObs` (asserting
     `ratio = n / d` unconditionally in `Γ`) collapses bypassed `d = 0` branches from `yes` (`{T}`)
     to `inconsistent` (`∅`).
   - `queryHypToRecordBreaksIsolation`: illegal flow `QueryHyp / NormConseq → RecordObs`
     (`known_primitives` writeback) corrupts an independent Question 2 from `{T, F}` (`unsettled`)
     to false certainty `{T}`.
   - `flatNullableCollapsesEpistemicStates`: any flat `Option Bool` register has cardinality `3 < 5`,
     making it mathematically impossible to injectively separate the five distinct workspace cell
     states `{UnassertedRecord, ValueTrue, ValueFalse, UndefinedPartial, FactualConflict}` (and
     likewise `K_fact` vs `K_rule`).

3. **Catala Default-Bilattice Algebraic Separation (`⊕_ev` vs. `⊕_norm` vs. `▷`):**
   - `evVsNormAlgebraicObstruction`: NO single binary merge operator on `FlatInfo V` can satisfy
     both factual corroboration idempotence (`v ⊕ v = v`) and Catala normative dual-exception
     conflict (`v ⊕ v = K`) on any nonempty value type `V`.
   - `evMergeProperties`: `⊕_ev` is commutative, associative, idempotent on values, has identity `U`,
     and absorbs `K`.
   - `normMergeProperties` & `catalaDefaultFactorization`: `⊕_norm` is commutative, associative,
     has identity `U`, absorbs `K`, yields `K` on ANY two simultaneously active exceptions even
     when equal, and every Catala default term `⟨e₁, …, eₙ | j ⊢ c⟩` factors identically as
     `(fold normMerge eᵢ) ▷ guard(j, c)`.
   - `kFactVsKRuleOverrideSeparation`: factual contradiction (`Γ = ∅`, impossible world) is
     irrecoverable under every prioritized override (`∅` stays `∅`), whereas normative conflict
     (`K_rule` inside a consistent world) IS cleanly resolved by a higher-priority override
     (`val v ▷ K_rule = val v`) — proving `K_fact` and `K_rule` cannot be collapsed.

4. **Partial-Assertion Semantics for Hybrid Quantities & Cross-Version Alpha-Renaming:**
   - `pureDerivedPreservesBypassedPartiality`: substituting guarded partiality `cd ⇒ (q = cz)`
     preserves `exempt ∨ (n / d ≤ 3) = {T}` at `d = 0`, whereas unconditional equality destroys it.
   - `hybridThreeLabelIrreducibleToTwoPin`: on `exempt ∨ h` for a partial hybrid Boolean leaf `h`
     at `exempt = true, d = 0`, pinning `h = yes` yields `∅`, pinning `h = no` yields `∅`, yet
     leaving `h = unsettled` yields `{T}` — proving `U ≠ T ∪ F` (`∅ ∪ ∅ ≠ {T}`).
   - `crossVersionAlphaRenamingExact`: comparing corpus versions `D₁` and `D₂` on a hybrid
     quantity (`$10M` vs `$20M`): sharing one variable spuriously collapses the divergence region
     to `∅` (UNSAT), while keeping `RecordObs` shared and alpha-renaming `CorpusDecl`/`DefEq`
     per version recovers the exact divergence band `($10M, $20M]` (`nonempty`).
-/

namespace S1

/-! ## 1. MECE Epistemic Provenance Lattice & Information-Flow Non-Interference -/

section ProvenanceLattice

/-- The five mutually exclusive, collectively exhaustive assertion provenance strata in a
shared semantic workspace:
- `recordObs`: ground factual observations from the case record `Γ` (monotonic accumulation);
- `corpusDecl`: versioned standing declarations from governing corpus `D_t`;
- `defEq`: guarded partial functional definitions `Δ_def(D_t)` (pure or hybrid);
- `normConseq`: derived Catala normative/rule consequences (scoped to corpus version + context);
- `queryHyp`: question-local hypothetical premises `H_q` (scoped to a single query). -/
inductive ProvenanceStratum : Type
  | recordObs
  | corpusDecl
  | defEq
  | normConseq
  | queryHyp
  deriving DecidableEq, Repr

/-- Information-flow partial order `s₁ ≤ s₂` ("data at stratum `s₁` may influence stratum `s₂`"):
- `recordObs` is ground (cannot be written by `corpusDecl`, `defEq`, `normConseq`, or `queryHyp`);
- `corpusDecl` is orthogonal to `recordObs` (neither flows into the other);
- both `recordObs` and `corpusDecl` flow upward into `defEq`, `normConseq`, and `queryHyp`;
- `defEq` flows upward into `normConseq` and `queryHyp`;
- `normConseq` flows upward into `queryHyp`;
- NO downward flow is permitted. -/
def stratumLe : ProvenanceStratum → ProvenanceStratum → Bool
  | .recordObs, .recordObs => true
  | .recordObs, .defEq => true
  | .recordObs, .normConseq => true
  | .recordObs, .queryHyp => true
  | .corpusDecl, .corpusDecl => true
  | .corpusDecl, .defEq => true
  | .corpusDecl, .normConseq => true
  | .corpusDecl, .queryHyp => true
  | .defEq, .defEq => true
  | .defEq, .normConseq => true
  | .defEq, .queryHyp => true
  | .normConseq, .normConseq => true
  | .normConseq, .queryHyp => true
  | .queryHyp, .queryHyp => true
  | _, _ => false

/-- **Exact Partial-Order Axioms & Orthogonality of `ProvenanceStratum`:**
1. `stratumLe` is reflexive, antisymmetric, and transitive.
2. `recordObs` and `corpusDecl` are strictly incomparable (orthogonal strata).
3. No higher stratum (`corpusDecl`, `defEq`, `normConseq`, `queryHyp`) can flow downward into
   `recordObs`. -/
theorem stratumLe_order :
    (∀ s, stratumLe s s = true) ∧
    (∀ s₁ s₂, stratumLe s₁ s₂ = true → stratumLe s₂ s₁ = true → s₁ = s₂) ∧
    (∀ s₁ s₂ s₃, stratumLe s₁ s₂ = true → stratumLe s₂ s₃ = true → stratumLe s₁ s₃ = true) ∧
    (stratumLe .corpusDecl .recordObs = false ∧ stratumLe .recordObs .corpusDecl = false) ∧
    (∀ s, stratumLe s .recordObs = true ↔ s = .recordObs) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
  · intro s; cases s <;> rfl
  · intro s₁ s₂ h1 h2; cases s₁ <;> cases s₂ <;> simp_all [stratumLe]
  · intro s₁ s₂ s₃ h1 h2; cases s₁ <;> cases s₂ <;> cases s₃ <;> simp_all [stratumLe]
  · intro s; cases s <;> simp [stratumLe]

/-- A provenance-tagged assertion in a shared workspace over world space `W`, corpus version
index `Ver`, and query identifier `QId`. -/
structure TaggedAssertion (W Ver QId : Type) where
  stratum : ProvenanceStratum
  corpusVer : Option Ver
  queryOwner : Option QId
  constraint : Set W

/-- Observer projection at lattice level `L` (and optional query scope `q`): retains ONLY
assertions whose stratum satisfies `stratumLe a.stratum L` and whose query ownership is either
shared (`none`) or belongs to `q`. -/
def viewAt {W Ver QId : Type} [DecidableEq QId]
    (L : ProvenanceStratum) (q : QId) (ws : List (TaggedAssertion W Ver QId)) :
    List (TaggedAssertion W Ver QId) :=
  ws.filter (fun a =>
    stratumLe a.stratum L &&
    match a.queryOwner with
    | none => true
    | some q' => decide (q' = q))

/-- The admissible world set induced by a list of workspace assertions (intersection of all
retained constraints). -/
def admissibleWorlds {W Ver QId : Type} (ws : List (TaggedAssertion W Ver QId)) : Set W :=
  {w : W | ∀ a ∈ ws, w ∈ a.constraint}

/-- **Workspace Information-Flow Non-Interference Theorem (Goguen–Meseguer / DCOI):**
1. Appending an assertion `a` whose stratum does NOT flow into `L` (`stratumLe a.stratum L = false`)
   leaves `viewAt L q ws` and its induced admissible world set **bit-for-bit identical**.
2. Appending an assertion owned by query `q₁` leaves `viewAt L q₂ ws` **bit-for-bit identical**
   for every distinct query `q₂ ≠ q₁`, even at the highest stratum `queryHyp`. -/
theorem workspaceViewNonInterference {W Ver QId : Type} [DecidableEq QId]
    (L : ProvenanceStratum) (q : QId) (ws : List (TaggedAssertion W Ver QId))
    (a : TaggedAssertion W Ver QId) :
    (stratumLe a.stratum L = false →
      viewAt L q (a :: ws) = viewAt L q ws ∧
      admissibleWorlds (viewAt L q (a :: ws)) = admissibleWorlds (viewAt L q ws)) ∧
    (∀ q₁, a.queryOwner = some q₁ → q₁ ≠ q →
      viewAt L q (a :: ws) = viewAt L q ws ∧
      admissibleWorlds (viewAt L q (a :: ws)) = admissibleWorlds (viewAt L q ws)) := by
  constructor
  · intro hno
    have hv : viewAt L q (a :: ws) = viewAt L q ws := by
      unfold viewAt; simp [List.filter_cons, hno]
    exact ⟨hv, by rw [hv]⟩
  · intro q₁ hown hne
    have hv : viewAt L q (a :: ws) = viewAt L q ws := by
      unfold viewAt; simp [List.filter_cons, hown, hne]
    exact ⟨hv, by rw [hv]⟩

/-- **Cross-Question Isolation Theorem (Eliminating `USEG_Q4` / `known_primitives` Contamination):**
For ANY two distinct questions `q₁ ≠ q₂` sharing a workspace `ws`, appending an arbitrary finite
batch `writes₁` of Question 1's derived `normConseq` or `queryHyp` assertions (each owned by `q₁`)
preserves Question 2's admissible world set and collecting answer image `eval '' Γ(q₂)`
**identically** for every evaluator `eval : W → O`. -/
theorem crossQuestionIsolation {W Ver QId O : Type} [DecidableEq QId]
    (q₁ q₂ : QId) (hne : q₁ ≠ q₂)
    (ws writes₁ : List (TaggedAssertion W Ver QId))
    (hown : ∀ a ∈ writes₁, a.queryOwner = some q₁)
    (L : ProvenanceStratum) (eval : W → O) :
    viewAt L q₂ (writes₁ ++ ws) = viewAt L q₂ ws ∧
    eval '' admissibleWorlds (viewAt L q₂ (writes₁ ++ ws)) =
      eval '' admissibleWorlds (viewAt L q₂ ws) := by
  have hv : viewAt L q₂ (writes₁ ++ ws) = viewAt L q₂ ws := by
    induction writes₁ with
    | nil => rfl
    | cons a rest ih =>
      have ha : a.queryOwner = some q₁ := hown a (List.mem_cons_self ..)
      have hrest : ∀ b ∈ rest, b.queryOwner = some q₁ := fun b hb =>
        hown b (List.mem_cons_of_mem a hb)
      rw [List.cons_append]
      rw [(workspaceViewNonInterference L q₂ (rest ++ ws) a).2 q₁ ha hne |>.1]
      exact ih hrest
  exact ⟨hv, by rw [hv]⟩

end ProvenanceLattice

/-! ## 2. Exact Downward-Flow Impossibility Theorems -/

section DownwardFlowFailures

/-- **Illegal Flow `CorpusDecl → RecordObs` (`record ▷ source`) Violates Theorem 1 No-Reversal:**
Suppose corpus `D` states standing cap `$10M` (`source = 10`), and the query asks whether
`cap ≤ 15`. On an empty record `Γ₀ = Set.univ`, illegally defaulting silent extractor output
to `source = 10` (`Γ_bad = {10}`) yields the settled singleton answer `{true}`. Yet a compatible
factual record stating an amendment raised the cap to `$20M` (`Γ₁ = {20} ⊆ Γ₀`) yields `{false}`,
reversing a settled proof (`{true} → {false}`). Keeping `Γ₀ = Set.univ` yields `{true, false}`,
preserving Galois monotonicity `{false} ⊆ {true, false}`. -/
theorem corpusToRecordBreaksNoReversal :
    let q : ℝ → Bool := fun cap => decide (cap ≤ 15)
    let Γ₀ : Set ℝ := Set.univ
    let Γ₁ : Set ℝ := {20}
    let Γ_defaultOnSilence : Set ℝ := {10}
    Γ₁ ⊆ Γ₀ ∧
    q '' Γ_defaultOnSilence = {true} ∧
    q '' Γ₁ = {false} ∧
    ¬ (q '' Γ₁ ⊆ q '' Γ_defaultOnSilence) ∧
    (q '' Γ₁ ⊆ q '' Γ₀) := by
  intro q Γ₀ Γ₁ Γ_defaultOnSilence
  refine ⟨Set.subset_univ _, ?_, ?_, ?_, ?_⟩
  · ext b; cases b <;> simp [Γ_defaultOnSilence, q] <;> norm_num
  · ext b; cases b <;> simp [Γ₁, q] <;> norm_num
  · intro hsub
    have hf : false ∈ q '' Γ₁ := ⟨20, rfl, by simp [q]; norm_num⟩
    have ht : false ∈ q '' Γ_defaultOnSilence := hsub hf
    rcases ht with ⟨x, hx, hqx⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp [q] at hqx
    norm_num at hqx
  · exact Set.image_mono (Set.subset_univ _)

/-- **Illegal Flow `DefEq → RecordObs` (Global `ratio == n / d`) Destroys Bypassed Partiality:**
On a record with `exempt = true` and `d = 0` (`n = 5`), the formula `exempt ∨ (n / d ≤ 3)`
short-circuits to `true` (`{true}`), whereas injecting `d ≠ 0` globally into `Γ` empties the
admissible world set (`∅`, falsely reporting `inconsistent`). -/
theorem defEqToRecordBreaksBypassedPartiality :
    let Γ_record : Set (Bool × ℝ) := {(true, 0)}
    let Γ_globalDef : Set (Bool × ℝ) := {w ∈ Γ_record | w.2 ≠ 0}
    let evalShortCircuit : Bool × ℝ → Option Bool := fun (ex, d) =>
      if ex then some true else if d ≠ 0 then some (decide (5 / d ≤ 3)) else none
    evalShortCircuit '' Γ_record = {some true} ∧
    evalShortCircuit '' Γ_globalDef = ∅ := by
  intro Γ_record Γ_globalDef evalShortCircuit
  constructor
  · ext y; simp [Γ_record, evalShortCircuit]
  · ext y; simp [Γ_globalDef, Γ_record]

/-- **Illegal Flow `QueryHyp → RecordObs` (`known_primitives` Writeback) Breaks Isolation:**
Question 1 assumes hypothetical premise `x = true` and writes it into the shared record register.
Question 2 asks `x` with no premise of its own: its true collecting image is `{false, true}`
(`unsettled`), whereas the contaminated shared register falsely settles Question 2 to `{true}`. -/
theorem queryHypToRecordBreaksIsolation :
    let Γ_true : Set Bool := Set.univ
    let Γ_poisoned : Set Bool := {true}
    let q₂ : Bool → Bool := id
    q₂ '' Γ_true = {false, true} ∧
    q₂ '' Γ_poisoned = {true} ∧
    q₂ '' Γ_true ≠ q₂ '' Γ_poisoned := by
  intro Γ_true Γ_poisoned q₂
  refine ⟨?_, ?_, ?_⟩
  · ext b; cases b <;> simp [Γ_true, q₂]
  · ext b; simp [Γ_poisoned, q₂]
  · intro heq
    have hmem : false ∈ q₂ '' Γ_true := ⟨false, Set.mem_univ _, rfl⟩
    rw [heq] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact Bool.noConfusion hfx

/-- Five distinct epistemic cell states of a single Boolean quantity in a semantic workspace:
`unassertedRecord` (record silent), `valueTrue`, `valueFalse`, `undefinedPartial` (division by
zero / unguarded partiality), and `factualConflict` (`K_fact`). -/
inductive EpistemicCell5 : Type
  | unassertedRecord
  | valueTrue
  | valueFalse
  | undefinedPartial
  | factualConflict
  deriving DecidableEq

instance : Fintype EpistemicCell5 := derive_fintype% _

/-- **Flat-Nullable Schema Impossibility Theorem:**
No function `enc : EpistemicCell5 → Option Bool` can be injective (`5 > 3`), proving that a flat
nullable compiler field (`Option Bool`) is mathematically forced to conflate at least two
distinct epistemic states. -/
theorem flatNullableCollapsesEpistemicStates (enc : EpistemicCell5 → Option Bool) :
    ¬ Function.Injective enc := by
  intro hinj
  have hle := Fintype.card_le_of_injective enc hinj
  have h5 : Fintype.card EpistemicCell5 = 5 := rfl
  have h3 : Fintype.card (Option Bool) = 3 := rfl
  omega

end DownwardFlowFailures

/-! ## 3. Catala Default-Bilattice Algebraic Separation (`⊕_ev` vs. `⊕_norm` vs. `▷`) -/

section CatalaBilattice

/-- Flat information lattice `I(V) = {U} ∪ V ∪ {K}` for any typed value domain `V`. -/
inductive FlatInfo (V : Type) : Type
  | unknown
  | val (v : V)
  | conflict
  deriving DecidableEq

/-- Factual accumulation (`⊕_ev`, idempotent corroboration): equal values corroborate (`v ⊕ v = v`),
distinct values yield factual contradiction (`K`). -/
def evMerge {V : Type} [DecidableEq V] : FlatInfo V → FlatInfo V → FlatInfo V
  | .unknown, y => y
  | x, .unknown => x
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .val v₁, .val v₂ => if v₁ = v₂ then .val v₁ else .conflict

/-- Catala normative exception combination (`⊕_norm`, non-idempotent conflict): ANY two
simultaneously firing unprioritized exceptions produce normative conflict `K`, EVEN WHEN their
values agree (`val v ⊕_norm val v = conflict`). -/
def normMerge {V : Type} : FlatInfo V → FlatInfo V → FlatInfo V
  | .unknown, y => y
  | x, .unknown => x
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .val _, .val _ => .conflict

/-- Prioritized override (`▷`): `exc ▷ base = base` if `exc = unknown`, else `exc`. -/
def overrideOp {V : Type} : FlatInfo V → FlatInfo V → FlatInfo V
  | .unknown, base => base
  | exc, _ => exc

/-- Guarded base rule `guard(j, c)`: yields `val c` if guard `j = true`, else `unknown`. -/
def guardRule {V : Type} (j : Bool) (c : V) : FlatInfo V :=
  if j then .val c else .unknown

/-- **Exact Algebraic Obstruction Between Factual Accumulation and Normative Exceptions:**
On any nonempty value domain `V`, NO single binary operator `op : FlatInfo V → FlatInfo V → FlatInfo V`
can simultaneously satisfy factual corroboration idempotence (`∀ v, op (val v) (val v) = val v`)
and Catala dual-exception conflict (`∀ v, op (val v) (val v) = conflict`). -/
theorem evVsNormAlgebraicObstruction {V : Type} [Nonempty V]
    (op : FlatInfo V → FlatInfo V → FlatInfo V) :
    ¬ ((∀ v : V, op (.val v) (.val v) = .val v) ∧
       (∀ v : V, op (.val v) (.val v) = .conflict)) := by
  rintro ⟨hidem, hconf⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := hidem v
  have h2 := hconf v
  rw [h1] at h2
  cases h2

/-- **Algebraic Laws of Factual Accumulation (`⊕_ev`):**
Commutative, associative, idempotent on values, unit `unknown`, absorbing `conflict`. -/
theorem evMergeProperties {V : Type} [DecidableEq V] :
    (∀ x y : FlatInfo V, evMerge x y = evMerge y x) ∧
    (∀ x y z : FlatInfo V, evMerge (evMerge x y) z = evMerge x (evMerge y z)) ∧
    (∀ x : FlatInfo V, evMerge .unknown x = x) ∧
    (∀ x : FlatInfo V, evMerge .conflict x = .conflict) ∧
    (∀ v : V, evMerge (.val v) (.val v) = .val v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [evMerge]
    rename_i v₁ v₂
    by_cases h : v₁ = v₂ <;> simp [h, eq_comm]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [evMerge] <;> split_ifs <;> simp_all [evMerge]
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro v; simp [evMerge]

/-- **Algebraic Laws of Normative Exception Combination (`⊕_norm`):**
Commutative, associative, unit `unknown`, absorbing `conflict`, and strictly non-idempotent
(`val v ⊕_norm val v = conflict`). -/
theorem normMergeProperties {V : Type} :
    (∀ x y : FlatInfo V, normMerge x y = normMerge y x) ∧
    (∀ x y z : FlatInfo V, normMerge (normMerge x y) z = normMerge x (normMerge y z)) ∧
    (∀ x : FlatInfo V, normMerge .unknown x = x) ∧
    (∀ x : FlatInfo V, normMerge .conflict x = .conflict) ∧
    (∀ v : V, normMerge (.val v) (.val v) = .conflict) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro v; rfl

/-- Direct count-based Catala default evaluation `⟨es | j ⊢ c⟩`:
- if any exception is `conflict`, result is `conflict`;
- if `0` exceptions are `val _`, evaluate `guard(j, c)`;
- if exactly `1` exception is `val v`, return `val v`;
- if `≥ 2` exceptions are `val _`, return `conflict` (even when their values coincide). -/
def catalaDirect {V : Type} (es : List (FlatInfo V)) (j : Bool) (c : V) : FlatInfo V :=
  if es.any (fun e => match e with | .conflict => true | _ => false) then .conflict
  else
    let vals := es.filterMap (fun e => match e with | .val v => some v | _ => none)
    match vals with
    | [] => guardRule j c
    | [v] => .val v
    | _ :: _ :: _ => .conflict

/-- **Exact Catala Default Factorization Theorem:**
For EVERY list of exceptions `es`, justification guard `j`, and base consequence `c`:
`catalaDirect es j c = overrideOp (es.foldr normMerge .unknown) (guardRule j c)`. -/
theorem catalaDefaultFactorization {V : Type} (es : List (FlatInfo V)) (j : Bool) (c : V) :
    catalaDirect es j c = overrideOp (es.foldr normMerge .unknown) (guardRule j c) := by
  have hfold : ∀ l : List (FlatInfo V),
      l.foldr normMerge .unknown =
      if l.any (fun e => match e with | .conflict => true | _ => false) then .conflict
      else
        match l.filterMap (fun e => match e with | .val v => some v | _ => none) with
        | [] => .unknown
        | [v] => .val v
        | _ :: _ :: _ => .conflict := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, ih, List.any_cons, List.filterMap_cons]
      cases x with
      | unknown =>
        simp [normMerge]
      | conflict =>
        simp only [Bool.true_or, ↓reduceIte]
        exact (normMergeProperties).2.2.2.1 _
      | val v =>
        simp only [Bool.false_or]
        by_cases hc : xs.any (fun e => match e with | .conflict => true | _ => false)
        · simp [hc, normMerge]
        · simp only [hc, ↓reduceIte]
          cases hfm : xs.filterMap (fun e => match e with | .val v => some v | _ => none) with
          | nil => rfl
          | cons v' rest =>
            cases rest with
            | nil => rfl
            | cons _ _ => rfl
  unfold catalaDirect
  rw [hfold es]
  by_cases hc : es.any (fun e => match e with | .conflict => true | _ => false)
  · simp [hc, overrideOp]
  · simp only [hc, ↓reduceIte]
    cases es.filterMap (fun e => match e with | .val v => some v | _ => none) with
    | nil => rfl
    | cons v rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rfl

/-- **Exact Separation of Factual Contradiction (`K_fact = ∅`) vs. Normative Conflict (`K_rule`):**
1. Inside an impossible factual world (`Γ = ∅`), applying any higher-priority rule override `high`
   across admissible worlds still yields the empty collecting image `∅` (irrecoverable).
2. Inside a consistent factual world (`Γ = {w₀}`), a lower-tier normative conflict `K_rule` IS
   cleanly resolved by a higher-priority exception `val v_high ▷ K_rule = val v_high` (`{val v_high} ≠ ∅`). -/
theorem kFactVsKRuleOverrideSeparation {W V : Type} (w₀ : W) (vHigh : V) :
    let Γ_kFact : Set W := ∅
    let Γ_consistent : Set W := {w₀}
    let lowerRule : W → FlatInfo V := fun _ => .conflict
    let highOverride : W → FlatInfo V := fun _ => .val vHigh
    let composed : W → FlatInfo V := fun w => overrideOp (highOverride w) (lowerRule w)
    composed '' Γ_kFact = ∅ ∧
    composed '' Γ_consistent = {.val vHigh} ∧
    composed '' Γ_kFact ≠ composed '' Γ_consistent := by
  intro Γ_kFact Γ_consistent lowerRule highOverride composed
  refine ⟨by simp [Γ_kFact], ?_, ?_⟩
  · ext y; simp [Γ_consistent, composed, highOverride, lowerRule, overrideOp]
  · intro heq
    have hmem : FlatInfo.val vHigh ∈ composed '' Γ_consistent :=
      ⟨w₀, rfl, by simp [composed, highOverride, lowerRule, overrideOp]⟩
    rw [← heq] at hmem
    simp [Γ_kFact] at hmem

end CatalaBilattice

/-! ## 4. Partial-Assertion Hybrid Semantics & Cross-Version Alpha-Renaming -/

section PartialHybridAndDiff

/-- **Hybrid Partial Boolean Leaf Non-Reducibility to 2-Pin Completion (`U ≠ T ∪ F`):**
Consider `exempt ∨ h` where `h` is a hybrid partial Boolean leaf with definedness guard
`cd_h(d) := (d ≠ 0)`. On a record with `exempt = true` and `d = 0`:
- Label `yes` asserts `cd_h ∧ h` → admissible world set `∅` (`inconsistent`);
- Label `no` asserts `cd_h ∧ ¬h` → admissible world set `∅` (`inconsistent`);
- Label `unsettled` asserts nothing (`[]`) → `exempt = true` short-circuits `exempt ∨ h` to `{true}`!
Hence `image(unsettled) = {true} ≠ ∅ = image(yes) ∪ image(no)`, proving 2-pin completion fails. -/
theorem hybridThreeLabelIrreducibleToTwoPin :
    let world : Type := Bool × ℝ × Bool -- (exempt, d, sem_h)
    let Γ_base : Set world := {w | w.1 = true ∧ w.2.1 = 0}
    let cd_h : world → Prop := fun w => w.2.1 ≠ 0
    let Γ_yes : Set world := {w ∈ Γ_base | cd_h w ∧ w.2.2 = true}
    let Γ_no : Set world := {w ∈ Γ_base | cd_h w ∧ w.2.2 = false}
    let Γ_unsettled : Set world := Γ_base
    let evalOr : world → Bool := fun w => w.1 || w.2.2
    evalOr '' Γ_yes = ∅ ∧
    evalOr '' Γ_no = ∅ ∧
    evalOr '' Γ_unsettled = {true} ∧
    evalOr '' Γ_unsettled ≠ (evalOr '' Γ_yes) ∪ (evalOr '' Γ_no) := by
  intro world Γ_base cd_h Γ_yes Γ_no Γ_unsettled evalOr
  have hY : evalOr '' Γ_yes = ∅ := by
    ext b; simp [Γ_yes, Γ_base, cd_h]
  have hN : evalOr '' Γ_no = ∅ := by
    ext b; simp [Γ_no, Γ_base, cd_h]
  have hU : evalOr '' Γ_unsettled = {true} := by
    ext b; constructor
    · rintro ⟨⟨ex, d, s⟩, ⟨hex, _⟩, rfl⟩
      dsimp only at hex
      simp [evalOr, hex]
    · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨(true, 0, false), ⟨rfl, rfl⟩, rfl⟩
  refine ⟨hY, hN, hU, ?_⟩
  rw [hY, hN, hU, Set.union_empty]
  intro h
  have : true ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton true
  exact Set.notMem_empty _ this

/-- **Cross-Version Alpha-Renaming Theorem for Hybrid Quantities (`Δ(P₁, P₂)`):**
Comparing two corpus versions `D₁` (`cap₁ = 10`) and `D₂` (`cap₂ = 20`) on query `exposure ≤ cap`:
1. **Conflated (un-renamed) hybrid variable `cap`:** conjoining `(cap = 10) ∧ (cap = 20)` makes
   the divergence region `Δ_shared` identically `∅` (falsely claiming `D₁` and `D₂` are equivalent!).
2. **Alpha-renamed `CorpusDecl`/`DefEq` (`cap₁, cap₂`) with shared `RecordObs` (`exposure`):**
   the divergence region `Δ_renamed` equals `{exposure | 10 < exposure ∧ exposure ≤ 20}` (exact
   nonempty witness `exposure = 15`). -/
theorem crossVersionAlphaRenamingExact :
    let Δ_shared : Set ℝ :=
      {exposure : ℝ | ∃ cap : ℝ, cap = 10 ∧ cap = 20 ∧
        decide (exposure ≤ cap) ≠ decide (exposure ≤ cap)}
    let Δ_renamed : Set ℝ :=
      {exposure : ℝ | ∃ cap₁ cap₂ : ℝ, cap₁ = 10 ∧ cap₂ = 20 ∧
        decide (exposure ≤ cap₁) ≠ decide (exposure ≤ cap₂)}
    Δ_shared = ∅ ∧
    Δ_renamed = Set.Ioc 10 20 ∧
    (15 : ℝ) ∈ Δ_renamed := by
  intro Δ_shared Δ_renamed
  refine ⟨?_, ?_, ?_⟩
  · ext e; simp [Δ_shared]
  · ext e; constructor
    · rintro ⟨c₁, c₂, rfl, rfl, hne⟩
      by_cases h1 : e ≤ 10 <;> by_cases h2 : e ≤ 20
      · simp [h1, h2] at hne
      · linarith
      · exact ⟨lt_of_not_ge h1, h2⟩
      · simp [h1, h2] at hne
    · rintro ⟨hgt, hle⟩
      refine ⟨10, 20, rfl, rfl, ?_⟩
      have h1 : ¬ e ≤ 10 := not_le.mpr hgt
      simp [h1, hle]
  · refine ⟨10, 20, rfl, rfl, ?_⟩
    have h1 : ¬ (15 : ℝ) ≤ 10 := by norm_num
    have h2 : (15 : ℝ) ≤ 20 := by norm_num
    simp [h1, h2]

end PartialHybridAndDiff

end S1
